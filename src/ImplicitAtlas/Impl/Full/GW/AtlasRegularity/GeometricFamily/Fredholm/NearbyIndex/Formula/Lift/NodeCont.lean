import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.FrameSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeEstimate

/-!
# Continuity of `coordField` at Unsmoothed Node Preimages

At an unsmoothed node preimage (`p.1 j = 0`), proves that `coordField g w p B x a` is continuous
using `Decode.Regular.exists_nodeCoordData`, `w.Embedded`, `bubbleEnd_isConstant_unique`, and
`B.e_cont`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- Continuity of `coordField` at any unsmoothed node preimage `y₀ ∈ (B.bundle.S.chart a).target`. -/
theorem node_continuousAt {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (B : BundleData I g p) {x : (w.f p).X}
    {C : ℝ} (hC : 0 < C)
    (hemb_node : ∀ j, let a := p.1 j
      let f := g.neckField p (w.fld p x) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * ‖x‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C * Real.exp (-g.D.δ * kind.region.distance y) * ‖x‖)
    (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hnotreg : (point g p ((B.bundle.S.chart a).symm y₀)).val ∉ g.D.reg) :
    ContinuousAt (coordField g w p B x a) y₀ := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  set z₀N : (fibCurve g p).N := (B.bundle.S.chart a).symm y₀
  set z₀ : g.D.Riem p := toRiem g p z₀N
  obtain ⟨cd⟩ := exists_nodeCoordData hg hp (by rwa [← point_eq_norm_nu] : ((g.D.norm p).ν z₀).val ∉ g.D.reg)
  have hu0 : g.u p (g.c.pair p cd.j 0) = g.node cd.j :=
    ((hg.2.2.2.2.1.2.2 p hp).2.2.2 cd.j).1 cd.ha
  obtain ⟨_, _, _, _, hneck, _⟩ := hsp.2.2.1 x
  have hnj := hneck cd.j
  simp only [CylSq, cd.ha, ↓reduceIte] at hnj
  obtain ⟨_, _, htrue_sp, _, _⟩ := hnj
  have hemb_j := hemb_node cd.j
  simp only [cd.ha, ↓reduceIte] at hemb_j
  obtain ⟨c, hc_const, _, hc_est⟩ := hemb_j
  have hc_eq : c = g.nodeFrame cd.j (w.fld p x (g.c.pair p cd.j 0)) :=
    bubbleEnd_isConstant_unique hc_const htrue_sp.2.2.1
  let NFinv : I.R →L[ℝ] I.V := (g.nodeFrame cd.j).symm.toLinearMap.toContinuousLinearMap
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let zc : ℂ → g.D.Riem p := fun w' => φ.symm (w' + φ z₀)
  let v : ℂ → I.V := fun w' =>
    g.tube.pt (g.u p ((g.D.norm p).ν (zc w'))) (g.node cd.j)
      (w.fld p x ((g.D.norm p).ν (zc w')))
  have hzc0 : zc 0 = z₀ := by
    simp only [zc, zero_add]; exact φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hv0 : v 0 = w.fld p x (g.c.pair p cd.j 0) := by
    simp only [v, hzc0, cd.hν₀, hu0]; exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node cd.j)).2.2.2 _
  have hNFinv_c : NFinv c = v 0 := by
    simp only [NFinv, hc_eq, hv0, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hcont_v : ContinuousAt v 0 := by
    have hbd : ∀ w' ∈ ball (0 : ℂ) cd.ρ,
        ‖v w' - v 0‖ ≤ ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖x‖ := by
      intro w' hw'
      by_cases hw0 : w' = 0
      · subst hw0
        simp only [sub_self, norm_zero, mul_zero, Real.zero_rpow hδ_pos.ne', zero_mul, le_refl]
      · obtain ⟨y, hval, _, hy1, hcyl, _, _⟩ := cd.hcyl w' ⟨hw', hw0⟩
        have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le
          (mul_pos cd.hc₁_pos (norm_pos_iff.2 hw0)) (cd.hζ_lower w' hw')
        have h0 := hc_est cd.b y hval 0 (by omega)
        rw [norm_iteratedFDeriv_zero] at h0
        have hexp : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) =
            ‖cd.ζ w'‖ ^ g.D.δ := by
          simp only [PieceKind.region, CylinderRegion.distance, hy1, sub_zero]
          rw [Real.rpow_def_of_pos hζ_pos]; congr 1; ring
        rw [hexp] at h0
        have hrpow : ‖cd.ζ w'‖ ^ g.D.δ ≤ (cd.c₂ * ‖w'‖) ^ g.D.δ :=
          Real.rpow_le_rpow (norm_nonneg _) (cd.hζ_upper w' hw') hδ_pos.le
        have hveq : v w' = NFinv (g.neckField p (w.fld p x) cd.j cd.b y) := by
          have hend : g.c.endPt p cd.j cd.b y = (g.D.norm p).ν (zc w') := by
            simp only [Cover.endPt, hcyl]; rfl
          simp only [NFinv, G.neckField, G.anchored, hend, LinearMap.coe_toContinuousLinearMap',
            LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, v]
        rw [hveq, ← hNFinv_c, ← map_sub]
        calc ‖NFinv (g.neckField p (w.fld p x) cd.j cd.b y - c)‖
            ≤ ‖NFinv‖ * ‖g.neckField p (w.fld p x) cd.j cd.b y - c‖ := NFinv.le_opNorm _
          _ ≤ ‖NFinv‖ * (C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (h0.trans (by gcongr)) (norm_nonneg _)
          _ = ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖x‖ := by ring
    have htend0 : Tendsto (fun w' : ℂ => ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖x‖)
        (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun w' : ℂ => (cd.c₂ * ‖w'‖) ^ g.D.δ) 0 :=
        (continuous_const.mul continuous_norm).continuousAt.rpow_const (Or.inr hδ_pos.le)
      simpa [Real.zero_rpow hδ_pos.ne'] using
        ((continuousAt_const.mul h1).mul continuousAt_const).tendsto
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos)] with w' hw'
      exact hbd w' hw') htend0
  let ψ : PlaneCoord → g.D.Riem p := fun y => toRiem g p ((B.bundle.S.chart a).symm y)
  have hψ_cont : ContinuousAt ψ y₀ :=
    (toRiem_chart_symm_contMDiffOn B a).continuousOn.continuousAt
      ((B.bundle.S.isOpen_target a).mem_nhds hy₀)
  let wChart : PlaneCoord → ℂ := fun y => φ (ψ y) - φ z₀
  have hψ0 : ψ y₀ = z₀ := rfl
  have hwChart_cont : ContinuousAt wChart y₀ := by
    have hφc : ContinuousAt φ (ψ y₀) := by
      rw [hψ0]; exact continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) z₀
    exact (hφc.comp hψ_cont).sub continuousAt_const
  have hwChart0 : wChart y₀ = 0 := by simp [wChart, ψ, z₀, z₀N]
  have hv_chart : ContinuousAt (fun y => g.tube.pt (g.u p (point g p ((B.bundle.S.chart a).symm y)))
      (g.node cd.j) (w.fld p x (point g p ((B.bundle.S.chart a).symm y)))) y₀ := by
    have htend : Tendsto (v ∘ wChart) (𝓝 y₀) (𝓝 (v 0)) :=
      hcont_v.tendsto.comp (by rw [← hwChart0]; exact hwChart_cont.tendsto)
    have hcomp : ContinuousAt (v ∘ wChart) y₀ := by
      simpa [ContinuousAt, Function.comp_apply, hwChart0] using htend
    refine hcomp.congr ?_
    filter_upwards [hψ_cont.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds
      (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀))] with y hy
    have hzc_eq : zc (wChart y) = ψ y := by simp only [zc, wChart, sub_add_cancel]; exact φ.left_inv hy
    simp only [Function.comp_apply, v, hzc_eq, point_eq_norm_nu, ψ]
  let u_y : PlaneCoord → I.X := fun y => g.u p (point g p ((B.bundle.S.chart a).symm y))
  have hu_y_cont : ContinuousAt u_y y₀ := by
    have hu_sm : Continuous (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
      (hg.2.2.2.2.1.2.2 p hp).1.continuous
    exact (hu_sm.continuousAt.comp hψ_cont).congr
      (Filter.Eventually.of_forall fun y => by simp [u_y, ψ, point_eq_norm_nu])
  have hu_y0 : u_y y₀ = g.node cd.j := by
    simp only [u_y, point_eq_norm_nu, z₀N]; change g.u p ((g.D.norm p).ν z₀) = g.node cd.j
    rw [cd.hν₀, hu0]
  have htar0 : (g.node cd.j, u_y y₀) ∈ g.tube.target := by
    rw [hu_y0]
    have h0 := hg.2.2.2.1.2.2.2.2.2.1 (g.node cd.j)
    simpa [h0.2.1] using (hg.2.2.2.1.2.2.2.2.2.2.1 _ h0.1).1
  let triv0 := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node cd.j)
  have hmem0 : g.node cd.j ∈ triv0.baseSet := mem_chart_source I.V (g.node cd.j)
  have hTX_cont : ContinuousAt (fun y => (⟨u_y y, w.fld p x (point g p ((B.bundle.S.chart a).symm y))⟩ :
      I.TX)) y₀ := by
    let const_sec : PlaneCoord → I.TX := fun y =>
      ⟨g.node cd.j, g.tube.pt (u_y y) (g.node cd.j) (w.fld p x (point g p ((B.bundle.S.chart a).symm y)))⟩
    have hcs_cont : ContinuousAt const_sec y₀ := by
      haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, I.V) (g.node cd.j)) := I.J.ac.finite
      let L : I.V →ₗ[ℝ] I.V := (triv0.linearEquivAt ℝ (g.node cd.j) hmem0).toLinearMap
      have hlin_c : Continuous (fun w' : I.V => triv0.toPartialHomeomorph.symm
          (g.node cd.j, (triv0.linearEquivAt ℝ (g.node cd.j) hmem0) w')) :=
        (triv0.toPartialHomeomorph.continuousOn_symm.comp_continuous
          (continuous_const.prod_mk continuous_id) (fun _ => triv0.mem_target.2 hmem0)).comp
          L.toContinuousLinearMap.continuous
      refine (hlin_c.continuousAt.comp hv_chart).congr (Filter.Eventually.of_forall fun y => ?_)
      have hsrc : const_sec y ∈ triv0.source := triv0.mem_source.2 hmem0
      have hfst : (triv0 (const_sec y)).1 = g.node cd.j := triv0.coe_fst hsrc
      have heq : (g.node cd.j, (triv0.linearEquivAt ℝ (g.node cd.j) hmem0) (const_sec y).2) =
          triv0 (const_sec y) := Prod.ext hfst.symm rfl
      change triv0.toPartialHomeomorph.symm
        (g.node cd.j, (triv0.linearEquivAt ℝ (g.node cd.j) hmem0) (const_sec y).2) = const_sec y
      rw [heq]
      exact triv0.left_inv hsrc
    have hproj_c : Continuous (fun t : I.TX => t.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))
    have hpt_c : ContinuousAt (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
        (const_sec y₀, u_y y₀) :=
      hg.2.2.2.1.2.2.2.2.1.continuousOn.continuousAt
        ((hg.2.2.2.1.2.1.preimage (hproj_c.prodMap continuous_id)).mem_nhds htar0)
    have hpair : ContinuousAt (fun y : PlaneCoord => (const_sec y, u_y y)) y₀ :=
      hcs_cont.prod hu_y_cont
    refine (ContinuousAt.comp (f := fun y : PlaneCoord => (const_sec y, u_y y)) hpt_c hpair).congr ?_
    filter_upwards [(continuousAt_const.prod hu_y_cont).eventually
      (hg.2.2.2.1.2.1.mem_nhds htar0)] with y hy
    have hsym := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hy).1
    have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hsym).2.2.2
      (w.fld p x (point g p ((B.bundle.S.chart a).symm y)))).1
    simp only [Function.comp_apply, const_sec, hinv]
  let e0 : I.V ≃ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) := (Module.finBasis ℝ I.V).equivFun
  let MB : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y i k => e0 (triv0 (⟨u_y y, B.e a ((B.bundle.S.chart a).symm y)
      (Pi.single k (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)⟩ : I.TX)).2 i
  have hMB_c : ∀ i k, ContinuousAt (fun y => MB y i k) y₀ := fun i k => by
    let fk : (fibCurve g p).N → I.TX := fun z =>
      ⟨fibMap g p ((fibCurve g p).ν z), B.e a z (Pi.single k (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ)⟩
    have hbe : ContinuousAt (fk ∘ (B.bundle.S.chart a).symm) y₀ :=
      ((B.e_cont a (Pi.single k (1 : ℝ))).continuousAt
        ((B.chart_holo a).1.mem_nhds ((B.bundle.S.chart a).map_target hy₀))).comp
        ((chart_symm_contMDiffOn B a).continuousOn.continuousAt
          ((B.bundle.S.isOpen_target a).mem_nhds hy₀))
    have ht_c : ContinuousAt (fun t : I.TX => (triv0 t).2) (fk ((B.bundle.S.chart a).symm y₀)) :=
      continuousAt_snd.comp (triv0.continuousOn.continuousAt
        (triv0.open_source.mem_nhds (triv0.mem_source.2 (by
          change u_y y₀ ∈ triv0.baseSet; rwa [hu_y0]))))
    have hcomp2 : ContinuousAt (fun y => (triv0 (fk ((B.bundle.S.chart a).symm y))).2) y₀ :=
      ContinuousAt.comp (f := fk ∘ (B.bundle.S.chart a).symm) ht_c hbe
    exact (ContinuousLinearMap.proj (R := ℝ) i).continuous.continuousAt.comp
      (e0.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp hcomp2)
  have hMB_mul : ∀ y (hyb : u_y y ∈ triv0.baseSet) (v' : Fin (Module.finrank ℝ I.V) → ℝ),
      (MB y).mulVec v' = e0 (triv0 (⟨u_y y, B.e a ((B.bundle.S.chart a).symm y) v'⟩ : I.TX)).2 := by
    intro y hyb v'
    let fB := ((triv0.linearEquivAt ℝ (u_y y) hyb).trans e0).toLinearMap.comp
      (B.e a ((B.bundle.S.chart a).symm y)).toLinearMap
    have hv' : v' = ∑ k, v' k • (Pi.single k (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change (MB y).mulVec v' = fB v'
    conv_rhs => rw [hv', map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have hMB_det : ∀ y, u_y y ∈ triv0.baseSet → (MB y).det ≠ 0 := fun y hyb => by
    have hinj : Function.Injective (MB y).mulVec := fun v₁ v₂ h12 => by
      rw [hMB_mul y hyb v₁, hMB_mul y hyb v₂] at h12
      exact (B.e a ((B.bundle.S.chart a).symm y)).injective
        ((triv0.linearEquivAt ℝ (u_y y) hyb).injective (e0.injective h12))
    by_contra h0
    obtain ⟨v', hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv_ne (hinj (by simpa [Matrix.mulVec_zero] using hv0))
  have hinv_c := continuousAt_matrix_inv hMB_c (hMB_det y₀ (by rwa [hu_y0]))
  let vec : PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ := fun y =>
    e0 (triv0 (⟨u_y y, w.fld p x (point g p ((B.bundle.S.chart a).symm y))⟩ : I.TX)).2
  have hvec_c : ContinuousAt vec y₀ :=
    e0.toLinearMap.toContinuousLinearMap.continuous.continuousAt.comp
      ((continuousAt_snd.comp (triv0.continuousOn.continuousAt
        (triv0.open_source.mem_nhds (triv0.mem_source.2 (by rwa [hu_y0]))))).comp hTX_cont)
  have hprod_c : ContinuousAt (fun y => (MB y)⁻¹.mulVec (vec y)) y₀ := by
    rw [continuousAt_pi]; intro i; simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finset_sum _ fun k _ =>
      (hinv_c i k).mul ((ContinuousLinearMap.proj (R := ℝ) k).continuous.continuousAt.comp hvec_c)
  refine hprod_c.congr ?_
  filter_upwards [hu_y_cont.eventually (triv0.open_baseSet.mem_nhds (by rwa [hu_y0]))] with y hyb
  have h1 : (MB y).mulVec (coordField g w p B x a y) = vec y := by
    rw [hMB_mul y hyb]; simp only [coordField, ContinuousLinearEquiv.apply_symm_apply, vec]
  rw [← h1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hMB_det y hyb)), Matrix.one_mulVec]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
